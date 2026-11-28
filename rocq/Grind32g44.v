(* ================================================================= *)
(* Phase 64: CASCADE64 segments CASCADE64ch. *)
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
               Grind32g43.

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

Lemma CASCADE64ch : forall w,
  hsteps (HB [51619; 28132; 2834; 448; 101; 53; 0] 40747 1 3 (repeat (1, 2) 211314 ++ (1738856, 2) :: (1, 1) :: repeat (1, 2) 4911636 ++ (3270554, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)
         (HB [51619; 28132; 2834; 448; 101; 53; 0] 252061 1 422631 ((1738856, 2) :: (1, 1) :: repeat (1, 2) 4911636 ++ (3270554, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
Proof.
  intro w.
  replace 252061 with (40747 + 211314)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 422631 with (3 + 2 * 211314)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 2880: M pop12 (211314,) *)
  apply (pop12 211314 [51619; 28132; 2834; 448; 101; 53; 0] 40747 3 ((1738856, 2) :: (1, 1) :: repeat (1, 2) 4911636 ++ (3270554, 2) :: (1, 1) :: repeat (1, 2) 34080801 ++ (74141868, 2) :: (1, 1) :: repeat (1, 2) 261712074 ++ (56957931, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
Qed.

(* CASCADE64ci: steps 2881-2936 of the CASCADE64 chain. *)
