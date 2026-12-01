(* ================================================================= *)
(* Phase 74: CASCADE74 segments CASCADE74hn. *)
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
               Grind42g136.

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

Lemma CASCADE74hn : forall w,
  hsteps (HB [259731; 163003; 19381; 12394; 2094; 407; 257; 35; 20; 0] 16829 1 3 (repeat (1, 2) 663620 ++ (938179, 2) :: (1, 1) :: repeat (1, 2) 6632716 ++ (42313757, 2) :: (1, 1) :: repeat (1, 2) 115022162 ++ (70308107, 2) :: (1, 1) :: repeat (1, 2) 726254231 ++ (1237775651, 2) :: (1, 1) :: repeat (1, 2) 4252256239 ++ (4258668631, 2) :: (1, 1) :: repeat (1, 2) 23473929928 ++ (75130235149, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1)
         (HB [259731; 163003; 19381; 12394; 2094; 407; 257; 35; 20; 0] 680449 1 1327243 ((938179, 2) :: (1, 1) :: repeat (1, 2) 6632716 ++ (42313757, 2) :: (1, 1) :: repeat (1, 2) 115022162 ++ (70308107, 2) :: (1, 1) :: repeat (1, 2) 726254231 ++ (1237775651, 2) :: (1, 1) :: repeat (1, 2) 4252256239 ++ (4258668631, 2) :: (1, 1) :: repeat (1, 2) 23473929928 ++ (75130235149, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1).
Proof.
  intro w.
  replace 680449 with (16829 + 663620)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 1327243 with (3 + 2 * 663620)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 6411: M pop12 (663620,) *)
  apply (pop12 663620 [259731; 163003; 19381; 12394; 2094; 407; 257; 35; 20; 0] 16829 3 ((938179, 2) :: (1, 1) :: repeat (1, 2) 6632716 ++ (42313757, 2) :: (1, 1) :: repeat (1, 2) 115022162 ++ (70308107, 2) :: (1, 1) :: repeat (1, 2) 726254231 ++ (1237775651, 2) :: (1, 1) :: repeat (1, 2) 4252256239 ++ (4258668631, 2) :: (1, 1) :: repeat (1, 2) 23473929928 ++ (75130235149, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1); closearith.
Qed.

(* CASCADE74ho: steps 6412-6417 of the CASCADE74 chain. *)
