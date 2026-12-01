(* ================================================================= *)
(* Phase 74: CASCADE74 segments CASCADE74ig. *)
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
               Grind42g147.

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

Lemma CASCADE74ig : forall w,
  hsteps (HB [55727; 29546; 2788; 481; 91; 57; 5] 25873 1 3 (repeat (1, 2) 191480 ++ (189118, 2) :: (1, 1) :: repeat (1, 2) 1620632 ++ (3357794, 2) :: (1, 1) :: repeat (1, 2) 14203614 ++ (13906527, 2) :: (1, 1) :: repeat (1, 2) 115022162 ++ (70308107, 2) :: (1, 1) :: repeat (1, 2) 726254231 ++ (1237775651, 2) :: (1, 1) :: repeat (1, 2) 4252256239 ++ (4258668631, 2) :: (1, 1) :: repeat (1, 2) 23473929928 ++ (75130235149, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1)
         (HB [55727; 29546; 2788; 481; 91; 57; 5] 217353 1 382963 ((189118, 2) :: (1, 1) :: repeat (1, 2) 1620632 ++ (3357794, 2) :: (1, 1) :: repeat (1, 2) 14203614 ++ (13906527, 2) :: (1, 1) :: repeat (1, 2) 115022162 ++ (70308107, 2) :: (1, 1) :: repeat (1, 2) 726254231 ++ (1237775651, 2) :: (1, 1) :: repeat (1, 2) 4252256239 ++ (4258668631, 2) :: (1, 1) :: repeat (1, 2) 23473929928 ++ (75130235149, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1).
Proof.
  intro w.
  replace 217353 with (25873 + 191480)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 382963 with (3 + 2 * 191480)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 6998: M pop12 (191480,) *)
  apply (pop12 191480 [55727; 29546; 2788; 481; 91; 57; 5] 25873 3 ((189118, 2) :: (1, 1) :: repeat (1, 2) 1620632 ++ (3357794, 2) :: (1, 1) :: repeat (1, 2) 14203614 ++ (13906527, 2) :: (1, 1) :: repeat (1, 2) 115022162 ++ (70308107, 2) :: (1, 1) :: repeat (1, 2) 726254231 ++ (1237775651, 2) :: (1, 1) :: repeat (1, 2) 4252256239 ++ (4258668631, 2) :: (1, 1) :: repeat (1, 2) 23473929928 ++ (75130235149, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1); closearith.
Qed.

(* CASCADE74ih: steps 6999-7005 of the CASCADE74 chain. *)
