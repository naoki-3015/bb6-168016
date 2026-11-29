(* ================================================================= *)
(* Phase 69: CASCADE69 segments CASCADE69bh. *)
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
               Grind37g32.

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

Lemma CASCADE69bh : forall w,
  hsteps (HB [138397; 82534; 11167; 1571; 839; 40; 14; 5] 59673 1 3 (repeat (1, 2) 457925 ++ (769367, 2) :: (1, 1) :: repeat (1, 2) 3202867 ++ (3824959, 2) :: (1, 1) :: repeat (1, 2) 18640764 ++ (7574654, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)
         (HB [138397; 82534; 11167; 1571; 839; 40; 14; 5] 517598 1 915853 ((769367, 2) :: (1, 1) :: repeat (1, 2) 3202867 ++ (3824959, 2) :: (1, 1) :: repeat (1, 2) 18640764 ++ (7574654, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1).
Proof.
  intro w.
  replace 517598 with (59673 + 457925)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 915853 with (3 + 2 * 457925)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 1963: M pop12 (457925,) *)
  apply (pop12 457925 [138397; 82534; 11167; 1571; 839; 40; 14; 5] 59673 3 ((769367, 2) :: (1, 1) :: repeat (1, 2) 3202867 ++ (3824959, 2) :: (1, 1) :: repeat (1, 2) 18640764 ++ (7574654, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); closearith.
Qed.

(* CASCADE69bi: steps 1964-1969 of the CASCADE69 chain. *)
