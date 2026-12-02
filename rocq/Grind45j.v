(* ================================================================= *)
(* Phase 77: CASCADE77 segments CASCADE77f and the CASCADE77 assembly. *)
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
               Grind45 Grind45g1 Grind45g2 Grind45g3 Grind45g4 Grind45s.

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

Lemma CASCADE77f : forall w,
  hsteps (HB [3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 7765314020469 1 3 (repeat (1, 2) 18687013175382 ++ w) 1)
         (HB [3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 26452327195851 1 37374026350767 (w) 1).
Proof.
  intro w.
  rewrite S77rf1.
  rewrite S77rf2.
  (* step 30: M pop12 (18687013175382,) *)
  apply (pop12 18687013175382 [3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 7765314020469 3 (w) 1); exact S77rf3.
Qed.

Lemma CASCADE77 : forall w,
  hsteps (HC [11684714049078; 1959700014303; 325047868718; 54625962029; 7334756709; 4984960966; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 0 3 2 (repeat (1, 2) 18687013175380 ++ w) 1)
         (HB [3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 26452327195851 1 37374026350767 (w) 1).
Proof.
  intro w.
  apply (hsteps_trans _ (HB [738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 4984960966 1 7334756711 (repeat (1, 2) 54625962029 ++ (215795944658, 2) :: (1, 1) :: repeat (1, 2) 1959700014303 ++ (7765314020470, 2) :: (1, 1) :: repeat (1, 2) 18687013175382 ++ w) 1)).
  { apply (CASCADE77a w). }
  apply (hsteps_trans _ (HB [738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 59610922995 1 116586680769 ((215795944658, 2) :: (1, 1) :: repeat (1, 2) 1959700014303 ++ (7765314020470, 2) :: (1, 1) :: repeat (1, 2) 18687013175382 ++ w) 1)).
  { apply (CASCADE77b w). }
  apply (hsteps_trans _ (HB [116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 215795944657 1 3 (repeat (1, 2) 1959700014303 ++ (7765314020470, 2) :: (1, 1) :: repeat (1, 2) 18687013175382 ++ w) 1)).
  { apply (CASCADE77c w). }
  apply (hsteps_trans _ (HB [116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 2175495958960 1 3919400028609 ((7765314020470, 2) :: (1, 1) :: repeat (1, 2) 18687013175382 ++ w) 1)).
  { apply (CASCADE77d w). }
  apply (hsteps_trans _ (HB [3919400028609; 2175495958960; 116586680769; 59610922995; 738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 7765314020469 1 3 (repeat (1, 2) 18687013175382 ++ w) 1)).
  { apply (CASCADE77e w). }
  apply (CASCADE77f w).
Qed.
