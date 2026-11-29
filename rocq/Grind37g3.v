(* ================================================================= *)
(* Phase 69: CASCADE69 segments CASCADE69d. *)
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
               Grind37s Grind37g2.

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

Lemma CASCADE69d : forall w,
  hsteps (HB [1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 10856905 1 18363893 (repeat (1, 2) 65147335 ++ (5034622510, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)
         (HB [1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 76004240 1 148658563 ((5034622510, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1).
Proof.
  intro w.
  rewrite S69rd1.
  rewrite S69rd2.
  (* step 24: M pop12 (65147335,) *)
  apply (pop12 65147335 [1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 10856905 18363893 ((5034622510, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); exact S69rd3.
Qed.

(* CASCADE69e: steps 25-80 of the CASCADE69 chain. *)
