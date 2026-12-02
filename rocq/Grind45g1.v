(* ================================================================= *)
(* Phase 77: CASCADE77 segments CASCADE77b. *)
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
               Grind45s Grind45.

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

Lemma CASCADE77b : forall w,
  hsteps (HB [738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 4984960966 1 7334756711 (repeat (1, 2) 54625962029 ++ (215795944658, 2) :: (1, 1) :: repeat (1, 2) 1959700014303 ++ (7765314020470, 2) :: (1, 1) :: repeat (1, 2) 18687013175382 ++ w) 1)
         (HB [738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 59610922995 1 116586680769 ((215795944658, 2) :: (1, 1) :: repeat (1, 2) 1959700014303 ++ (7765314020470, 2) :: (1, 1) :: repeat (1, 2) 18687013175382 ++ w) 1).
Proof.
  intro w.
  rewrite S77rb1.
  rewrite S77rb2.
  (* step 14: M pop12 (54625962029,) *)
  apply (pop12 54625962029 [738785132; 53365157; 10530727; 5292201; 1451615; 783327; 268955; 145038; 12518; 1604; 185; 122; 20; 0] 4984960966 7334756711 ((215795944658, 2) :: (1, 1) :: repeat (1, 2) 1959700014303 ++ (7765314020470, 2) :: (1, 1) :: repeat (1, 2) 18687013175382 ++ w) 1); exact S77rb3.
Qed.

(* CASCADE77c: steps 15-21 of the CASCADE77 chain. *)
