(* ================================================================= *)
(* Phase 74: CASCADE74 segments CASCADE74dz. *)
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
               Grind42g78.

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

Lemma CASCADE74dz : forall w,
  hsteps (HB [26673; 3431; 2523; 515; 259; 20; 0] 42000 1 40909 (repeat (1, 2) 200591 ++ (1324236, 2) :: (1, 1) :: repeat (1, 2) 3277526 ++ (1858452, 2) :: (1, 1) :: repeat (1, 2) 20972654 ++ (9026498, 2) :: (1, 1) :: repeat (1, 2) 160223670 ++ (141986630, 2) :: (1, 1) :: repeat (1, 2) 1063064057 ++ (5278472388, 2) :: (1, 1) :: repeat (1, 2) 11736964962 ++ (122078095007, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1)
         (HB [26673; 3431; 2523; 515; 259; 20; 0] 242591 1 442091 ((1324236, 2) :: (1, 1) :: repeat (1, 2) 3277526 ++ (1858452, 2) :: (1, 1) :: repeat (1, 2) 20972654 ++ (9026498, 2) :: (1, 1) :: repeat (1, 2) 160223670 ++ (141986630, 2) :: (1, 1) :: repeat (1, 2) 1063064057 ++ (5278472388, 2) :: (1, 1) :: repeat (1, 2) 11736964962 ++ (122078095007, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1).
Proof.
  intro w.
  replace 242591 with (42000 + 200591)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 442091 with (40909 + 2 * 200591)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 3740: M pop12 (200591,) *)
  apply (pop12 200591 [26673; 3431; 2523; 515; 259; 20; 0] 42000 40909 ((1324236, 2) :: (1, 1) :: repeat (1, 2) 3277526 ++ (1858452, 2) :: (1, 1) :: repeat (1, 2) 20972654 ++ (9026498, 2) :: (1, 1) :: repeat (1, 2) 160223670 ++ (141986630, 2) :: (1, 1) :: repeat (1, 2) 1063064057 ++ (5278472388, 2) :: (1, 1) :: repeat (1, 2) 11736964962 ++ (122078095007, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1); closearith.
Qed.

(* CASCADE74ea: steps 3741-3796 of the CASCADE74 chain. *)
