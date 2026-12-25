# 更新正五边形的构造

在 macOS 上双击 [更新作品.command](更新作品.command) 选择坐标表, 或在仓库根目录运行

```sh
python3 update.py /path/to/prototype.txt
```

坐标与顶点顺序见 [verify.py](../verify.py). 每行一个严格凸多边形, 顶点沿逆时针排列. 四个整组等距变换保持不变. 证书中的辅助分割点也要能用原表的分母 8 表示. 运行 `python3 update.py` 可重建当前版本.

需要 Python 3.10 或以上, Pillow, Playwright, Chrome, libwebp 的 img2webp 和 Lean 的 elan. 首次获取依赖后可用 `lake build` 单独复核几何定理, 用 `lake env lean tools/Check.lean` 查看四组坐标和公理依赖.

更新程序在临时目录生成图形和证明数据. 整数检查, Lean 编译, 公理检查以及图形与顶点比对通过后才替换本地文件. 程序不会推送到 GitHub. 仓库为私有时, GitHub Pages 不会发布演示. 直接用浏览器打开 [demo.html](../demo.html) 即可查看正五边形的演示.

正七边形的坐标表在 [heptagon/prototype.txt](../heptagon/prototype.txt). 在仓库根目录运行 `python3 heptagon/verify.py` 可用整数运算复核这份构造.

正九边形的坐标表在 [nonagon/prototype.txt](../nonagon/prototype.txt). 在仓库根目录运行 `c++ -std=c++17 -O3 nonagon/verify.cpp -o nonagon/verify && nonagon/verify < nonagon/prototype.txt` 可用整数运算复核这份构造.

正十二边形九等分的坐标表在 [dodecagon/prototype.txt](../dodecagon/prototype.txt). 在仓库根目录运行 `python3 dodecagon/verify.py` 可用整数运算复核这份构造.

正八边形六等分的坐标表在 [octagon/prototype.txt](../octagon/prototype.txt). 在仓库根目录运行 `python3 octagon/verify.py` 可用整数运算复核这份构造.
