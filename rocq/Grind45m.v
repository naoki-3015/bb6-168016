(* ================================================================= *)
(* Phase 77 (tail): the r31 = 2 closing (TOP77_2). *)
(* ================================================================= *)

Require Import List Bool Arith Lia ZArith.
Import ListNotations.
Require Import TM Sections Mirror TokenPass Recoord Era Esc Dev
               Grind Grind2 Grind3 Grind4 Grind5 Grind6 Grind7 Grind8
               Grind9 Grind10 Grind11 Grind12 Grind13 Grind14 Grind15
               Grind16 Grind17 Grind18 Grind19 Grind20 Grind21 Grind22
               Grind23 Grind24 Grind25 Grind26 Grind26a Grind26b
               Grind26c Grind26d Grind26e Grind26f Grind26g Grind27a
               Grind27b Grind27c Grind27d Grind27e Grind27f Grind27g
               Grind45a.
(* Section equality: componentwise, arithmetic leaves by lia.      *)
Ltac sec_eq :=
  repeat (first [ solve [reflexivity] | solve [lia] | f_equal ]).

(* Closed-numeral arithmetic: literals >= 7426 are parsed as       *)
(* Nat.of_num_uint atoms, which lia cannot relate to variables;    *)
(* for purely closed <= goals the boolean check decides them.      *)
Ltac closearith :=
  first [ lia
        | cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc];
          try (rewrite !Nat.tail_mul_spec); nia ].

Lemma TOP77_2 : forall beta, 2 <= beta ->
  hsteps (HB [3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 26452327195851 1 37374026350767
            ((2, 2) :: (1, 1) :: repeat (1, 2) (beta - 1)) 1)
         (HB [26452327195852; 3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0]
            (37374026350768 + (beta - 1)) 1 (2 * beta + 1) [] 1).
Proof.
  intros beta Hb.
  apply (hsteps_trans _ (HB [26452327195852; 3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 37374026350768 1 3 (repeat (1, 2) (beta - 1)) 1)).
  { rewrite NUM77e'. rewrite NUM77f'. rewrite NUM77g.
    apply (sTRANS2_1 [3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 26452327195851
           37374026350766 1 (repeat (1, 2) (beta - 1)) 1); lia. }
  apply (CASCADE_POPFIN [26452327195852; 3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 37374026350768 beta); lia.
Qed.

Print Assumptions TOP77_2.
