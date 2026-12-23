module

public import Pentagon
meta import Pentagon.Core
meta import Pentagon.Data
meta import Pentagon

open Pentagon
#eval IO.println <| String.intercalate "\n" <|
  (List.finRange 4).flatMap fun i =>
    prototypeRaw.map fun cell =>
      String.intercalate " " (cell.flatMap fun p =>
        let v := qTransform (demoToPartIndex i) p
        [toString v.p.a, toString v.p.b, toString v.q.a, toString v.q.b])
#print axioms Pentagon.dissection_certificate_valid
#print axioms Pentagon.regularPentagon_four_congruent_dissection
#print axioms Pentagon.demo_successive_motions
#print axioms Pentagon.demo_return_motion_conj
#print axioms Pentagon.exists_regularPentagon_four_congruent_dissection
#print axioms Pentagon.parts_iUnion_eq_regularPentagon
#print axioms Pentagon.parts_pairwise_disjoint_interior
#print axioms Pentagon.all_cells_pairwise_disjoint_interior
