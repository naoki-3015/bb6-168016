(* ================================================================= *)
(* Phase 68: CASCADE68 segments CASCADE68bu. *)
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
               Grind36s Grind36g39.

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

Lemma CASCADE68bu : forall w,
  hsteps (HB [4474562; 550297; 158739; 79398; 5485; 1375; 737; 191; 107; 35; 20; 0] 7004690 1 5195204 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 26753484 ++ (138786233, 2) :: (1, 1) :: repeat (1, 2) 389207052 ++ (857216150, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1)
         (HB [4474562; 550297; 158739; 79398; 5485; 1375; 737; 191; 107; 35; 20; 0] 7004691 1 5195206 ((1, 1) :: repeat (1, 2) 26753484 ++ (138786233, 2) :: (1, 1) :: repeat (1, 2) 389207052 ++ (857216150, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1).
Proof.
  intro w.
  rewrite S68rbu1.
  rewrite S68rbu2.
  (* step 2399: M pop12 (1,) *)
  apply (pop12 1 [4474562; 550297; 158739; 79398; 5485; 1375; 737; 191; 107; 35; 20; 0] 7004690 5195204 ((1, 1) :: repeat (1, 2) 26753484 ++ (138786233, 2) :: (1, 1) :: repeat (1, 2) 389207052 ++ (857216150, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1); exact S68rbu3.
Qed.

(* CASCADE68bv: steps 2400-2400 of the CASCADE68 chain. *)
