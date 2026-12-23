// Exact check of four congruent parts of a regular nonagon.
// clang++ -std=c++17 -O3 verify.cpp -o verify && ./verify < prototype.txt
// Each line lists the vertices of a strictly convex polygon counterclockwise.
// Their union is P. We check that the oriented boundaries of P, G(P), S(P),
// S(G(P)) sum to that of the nonagon and that the areas agree exactly.
// G(w) = z^4*w + (1-z^8)/4, and S is complex conjugation.
// Let z=exp(2*pi*i/9), t=z+1/z. Each point represents
// (a+b*t+c*t^2+(d+e*t+f*t^2)*z)/24. No floating point operations.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using I=long long;
using Big=__int128;
using Point=array<I,6>;
using Real=array<I,3>;
using Key=array<int,7>;
int row;
void require(bool ok,const char* why){
    if(!ok){cerr<<"Row "<<row<<": "<<why<<"\n";exit(1);}
}
void bound(const Point& x){for(auto a:x)require(-100000<=a&&a<=100000,"range");}
Point sub(Point x,const Point& y){for(int i=0;i<6;i++)x[i]-=y[i];return x;}
Point R(Point p){ // multiplication by z
    auto [a,b,c,d,e,f]=p;
    Point q={-d,-e,-f,a-f,b+d+3*f,c+e};bound(q);return q;
}
Point S(Point p){
    auto [a,b,c,d,e,f]=p;
    Point q={a-f,b+d+3*f,c+e,-d,-e,-f};bound(q);return q;
}
vector<Point> T,dirs;
Point shift;
Point G(Point x){
    x=R(R(R(R(x))));
    for(int i=0;i<6;i++)x[i]+=shift[i];
    bound(x);return x;
}
Real product(const Point& x,const Point& y){ // real coefficient of x times z coefficient of y
    auto [a,b,c,h,i,j]=x;
    auto [k,l,m,d,e,f]=y;
    I u=b*f+c*e,v=c*f;
    return {a*d-u,a*e+b*d+3*u-v,a*f+b*e+c*d+3*v};
}
Real det(const Point& x,const Point& y){
    auto a=product(x,y),b=product(y,x);
    return {a[0]-b[0],a[1]-b[1],a[2]-b[2]};
}
const Big H=Big(1)<<40;
Big L=H;
void init(){
    // isolate the unique root of t^3-3*t+1 in (1,2).
    for(Big j=H/2;j;j/=2){
        Big k=L+j;
        if(k*k*k-3*k*H*H+H*H*H<0)L=k;
    }
    Point x={24,0,0,0,0,0};
    for(int i=0;i<9;i++){T.push_back(x);x=R(x);}
    shift=sub(T[0],T[8]);for(auto& a:shift){require(a%4==0,"shift");a/=4;}
    dirs=T;x=sub(T[1],T[8]);
    for(int i=0;i<9;i++){dirs.push_back(x);x=R(x);}
}
bool positive(Real d){
    for(auto v:d)require(abs(v)<(1LL<<41),"det range");
    auto [a,b,c]=d;
    return a*H*H+b*L*H+c*L*L>abs(b)*H+abs(c)*(2*L+1);
}
int direction(Point e){
    require(e!=Point{},"zero edge");
    for(int j=0;j<18;j++)if(det(dirs[j],e)==Real{})return j;
    require(false,"unrecognized direction");return -1;
}
struct Hash{
    size_t operator()(const Key& k)const{
        size_t h=17;
        for(int v:k)h=(h^size_t(v))*1099511628211ULL;
        return h;
    }
};
unordered_map<Key,I,Hash> chain;
array<Big,3> area{};
void mark(Point x,int j,I v){
    Key k{};copy(x.begin(),x.end(),k.begin());k[6]=j;
    auto it=chain.emplace(k,0).first;
    it->second+=v;
    if(!it->second)chain.erase(it);
}
void draw(const vector<Point>& p,int m){
    Point u=p.back();
    for(Point v:p){
        int j=direction(sub(v,u));
        mark(u,j,-m);mark(v,j,m);
        auto a=det(u,v);
        for(int k=0;k<3;k++)area[k]+=m*a[k];
        u=v;
    }
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    init();draw(T,-1);
    I polys=0,edges=0;
    string s;
    while(getline(cin,s)){
        require(++row<=1000000,"rows");
        istringstream in(s);
        vector<Point> p;
        while((in>>ws).peek()!=EOF){
            Point v;for(I& k:v)require(bool(in>>k),"vertex");bound(v);
            p.push_back(v);require(p.size()<=32,"size");
        }
        require(p.size()>=3,"size");
        for(size_t i=0;i<p.size();i++){
            auto j=(i+1)%p.size();
            for(size_t k=0;k<p.size();k++)if(k!=i&&k!=j)
                require(positive(det(sub(p[j],p[i]),sub(p[k],p[i]))),"convexity");
        }
        polys++;edges+=p.size();
        draw(p,1);
        vector<Point> rotated,reflected,both;
        for(auto x:p){
            auto y=G(x);
            rotated.push_back(y);
            reflected.push_back(S(x));
            both.push_back(S(y));
        }
        draw(rotated,1);
        draw(reflected,-1);
        draw(both,-1);
    }
    require(cin.eof()&&!cin.bad()&&row>0,"input");
    cout<<polys<<" convex polygons, "<<edges<<" edges in P.\n";
    cout<<chain.size()<<" uncancelled endpoint records.\n";
    int left=8;for(auto& [k,v]:chain){if(!left--)break;for(auto x:k)cerr<<x<<" ";cerr<<"value="<<v<<endl;}
    require(chain.empty(),"boundary");
    require(area==array<Big,3>{},"area");
    cout<<"Exact area difference zero. PASS.\n";
    return 0;
}
