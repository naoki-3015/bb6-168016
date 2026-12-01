(* ================================================================= *)
(* Phase 74: CASCADE74 segments CASCADE74as. *)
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
               Grind42g26.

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

Lemma CASCADE74as : forall w,
  hsteps (HB [27165; 4569; 2380; 229; 44; 20] 44286 1 28274 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 845788 ++ (4476543, 2) :: (1, 1) :: repeat (1, 2) 10147323 ++ (13923856, 2) :: (1, 1) :: repeat (1, 2) 55522238 ++ (82500695, 2) :: (1, 1) :: repeat (1, 2) 490281680 ++ (1536118026, 2) :: (1, 1) :: repeat (1, 2) 5868482479 ++ (145552024933, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1)
         (HB [27165; 4569; 2380; 229; 44; 20] 44288 1 28277 (repeat (1, 2) 845788 ++ (4476543, 2) :: (1, 1) :: repeat (1, 2) 10147323 ++ (13923856, 2) :: (1, 1) :: repeat (1, 2) 55522238 ++ (82500695, 2) :: (1, 1) :: repeat (1, 2) 490281680 ++ (1536118026, 2) :: (1, 1) :: repeat (1, 2) 5868482479 ++ (145552024933, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1).
Proof.
  intro w.
  (* step 1273: M pop12 (1,) *)
  apply (hsteps_trans _ (HB [27165; 4569; 2380; 229; 44; 20] 44287 1 28276 ((1, 1) :: repeat (1, 2) 845788 ++ (4476543, 2) :: (1, 1) :: repeat (1, 2) 10147323 ++ (13923856, 2) :: (1, 1) :: repeat (1, 2) 55522238 ++ (82500695, 2) :: (1, 1) :: repeat (1, 2) 490281680 ++ (1536118026, 2) :: (1, 1) :: repeat (1, 2) 5868482479 ++ (145552024933, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1)).
  {
    apply (pop12 1 [27165; 4569; 2380; 229; 44; 20] 44286 28274 ((1, 1) :: repeat (1, 2) 845788 ++ (4476543, 2) :: (1, 1) :: repeat (1, 2) 10147323 ++ (13923856, 2) :: (1, 1) :: repeat (1, 2) 55522238 ++ (82500695, 2) :: (1, 1) :: repeat (1, 2) 490281680 ++ (1536118026, 2) :: (1, 1) :: repeat (1, 2) 5868482479 ++ (145552024933, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1); closearith.
  }
  (* step 1274: P POP *)
  apply (sPOP1 [27165; 4569; 2380; 229; 44; 20] 44287 28276 (repeat (1, 2) 845788 ++ (4476543, 2) :: (1, 1) :: repeat (1, 2) 10147323 ++ (13923856, 2) :: (1, 1) :: repeat (1, 2) 55522238 ++ (82500695, 2) :: (1, 1) :: repeat (1, 2) 490281680 ++ (1536118026, 2) :: (1, 1) :: repeat (1, 2) 5868482479 ++ (145552024933, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1); closearith.
Qed.

(* CASCADE74at: steps 1275-1275 of the CASCADE74 chain. *)
