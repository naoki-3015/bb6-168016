(* ================================================================= *)
(* Phase 72: CASCADE72 segments CASCADE72il. *)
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
               Grind40g154.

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

Lemma CASCADE72il : forall w,
  hsteps (HB [50850; 4631; 1231; 719; 151; 77; 35; 20; 0] 91400 1 69755 (repeat (1, 2) 1644654 ++ (20011192, 2) :: (1, 1) :: repeat (1, 2) 46102011 ++ (1240062037, 2) :: (1, 1) :: repeat (1, 2) 2590822304 ++ (200913046, 2) :: (1, 1) :: repeat (1, 2) 11147023757 ++ (41011264838, 2) :: (1, 1) :: repeat (1, 2) 104929788254 ++ (6976011099, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1)
         (HB [50850; 4631; 1231; 719; 151; 77; 35; 20; 0] 1736054 1 3359063 ((20011192, 2) :: (1, 1) :: repeat (1, 2) 46102011 ++ (1240062037, 2) :: (1, 1) :: repeat (1, 2) 2590822304 ++ (200913046, 2) :: (1, 1) :: repeat (1, 2) 11147023757 ++ (41011264838, 2) :: (1, 1) :: repeat (1, 2) 104929788254 ++ (6976011099, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1).
Proof.
  intro w.
  replace 1736054 with (91400 + 1644654)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 3359063 with (69755 + 2 * 1644654)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 6820: M pop12 (1644654,) *)
  apply (pop12 1644654 [50850; 4631; 1231; 719; 151; 77; 35; 20; 0] 91400 69755 ((20011192, 2) :: (1, 1) :: repeat (1, 2) 46102011 ++ (1240062037, 2) :: (1, 1) :: repeat (1, 2) 2590822304 ++ (200913046, 2) :: (1, 1) :: repeat (1, 2) 11147023757 ++ (41011264838, 2) :: (1, 1) :: repeat (1, 2) 104929788254 ++ (6976011099, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1); closearith.
Qed.

(* CASCADE72im: steps 6821-6876 of the CASCADE72 chain. *)
