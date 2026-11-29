(* ================================================================= *)
(* Phase 68: CASCADE68 segments CASCADE68bn. *)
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
               Grind36e25 Grind36e30 Grind36g32.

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

Lemma CASCADE68bn : forall w,
  hsteps (HC [79398; 5485; 1375; 737; 191; 107; 35; 20; 0] 158738 3 2 ((59016, 2) :: (1, 1) :: repeat (1, 2) 491276 ++ (20677, 2) :: (1, 1) :: repeat (1, 2) 3492006 ++ (5195205, 2) :: (1, 1) :: repeat (1, 2) 26753484 ++ (138786233, 2) :: (1, 1) :: repeat (1, 2) 389207052 ++ (857216150, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1)
         (HB [158739; 79398; 5485; 1375; 737; 191; 107; 35; 20; 0] 59021 1 3 (repeat (1, 2) 491276 ++ (20677, 2) :: (1, 1) :: repeat (1, 2) 3492006 ++ (5195205, 2) :: (1, 1) :: repeat (1, 2) 26753484 ++ (138786233, 2) :: (1, 1) :: repeat (1, 2) 389207052 ++ (857216150, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1).
Proof.
  intro w.
  (* step 2381: CLEANG_even 29507 *)
  apply (hsteps_trans _ (HB [79398; 5485; 1375; 737; 191; 107; 35; 20; 0] 158738 1 59020 ((2, 2) :: (1, 1) :: repeat (1, 2) 491276 ++ (20677, 2) :: (1, 1) :: repeat (1, 2) 3492006 ++ (5195205, 2) :: (1, 1) :: repeat (1, 2) 26753484 ++ (138786233, 2) :: (1, 1) :: repeat (1, 2) 389207052 ++ (857216150, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1)).
  {
    rewrite NUM68X218.
    rewrite NUM68X219.
    apply (CLEANG_even 29507 [79398; 5485; 1375; 737; 191; 107; 35; 20; 0] 158738 ((1, 1) :: repeat (1, 2) 491276 ++ (20677, 2) :: (1, 1) :: repeat (1, 2) 3492006 ++ (5195205, 2) :: (1, 1) :: repeat (1, 2) 26753484 ++ (138786233, 2) :: (1, 1) :: repeat (1, 2) 389207052 ++ (857216150, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1); closearith.
  }
  (* step 2382: P TRANS2_1 *)
  rewrite NUM68X220.
  apply (sTRANS2_1 [79398; 5485; 1375; 737; 191; 107; 35; 20; 0] 158738 59019 1 (repeat (1, 2) 491276 ++ (20677, 2) :: (1, 1) :: repeat (1, 2) 3492006 ++ (5195205, 2) :: (1, 1) :: repeat (1, 2) 26753484 ++ (138786233, 2) :: (1, 1) :: repeat (1, 2) 389207052 ++ (857216150, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1); closearith.
Qed.

(* CASCADE68bo: steps 2383-2383 of the CASCADE68 chain. *)
