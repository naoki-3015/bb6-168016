(* ================================================================= *)
(* Phase 72: CASCADE72 segments CASCADE72he. *)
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
               Grind40g134.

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

Lemma CASCADE72he : forall w,
  hsteps (HB [31093; 18750; 2511; 493; 254; 33; 19; 0] 26307 1 3 (repeat (1, 2) 134064 ++ (9766507, 2) :: (1, 1) :: repeat (1, 2) 20339240 ++ (36854912, 2) :: (1, 1) :: repeat (1, 2) 1295411150 ++ (5382557656, 2) :: (1, 1) :: repeat (1, 2) 11147023757 ++ (41011264838, 2) :: (1, 1) :: repeat (1, 2) 104929788254 ++ (6976011099, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1)
         (HB [31093; 18750; 2511; 493; 254; 33; 19; 0] 160371 1 268131 ((9766507, 2) :: (1, 1) :: repeat (1, 2) 20339240 ++ (36854912, 2) :: (1, 1) :: repeat (1, 2) 1295411150 ++ (5382557656, 2) :: (1, 1) :: repeat (1, 2) 11147023757 ++ (41011264838, 2) :: (1, 1) :: repeat (1, 2) 104929788254 ++ (6976011099, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1).
Proof.
  intro w.
  replace 160371 with (26307 + 134064)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 268131 with (3 + 2 * 134064)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 5818: M pop12 (134064,) *)
  apply (pop12 134064 [31093; 18750; 2511; 493; 254; 33; 19; 0] 26307 3 ((9766507, 2) :: (1, 1) :: repeat (1, 2) 20339240 ++ (36854912, 2) :: (1, 1) :: repeat (1, 2) 1295411150 ++ (5382557656, 2) :: (1, 1) :: repeat (1, 2) 11147023757 ++ (41011264838, 2) :: (1, 1) :: repeat (1, 2) 104929788254 ++ (6976011099, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1); closearith.
Qed.

(* CASCADE72hf: steps 5819-5874 of the CASCADE72 chain. *)
