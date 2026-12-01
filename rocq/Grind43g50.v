(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75cm. *)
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
               Grind43g49.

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

Lemma CASCADE75cm : forall w,
  hsteps (HB [132251; 86512; 16539; 2817; 1428; 431; 266; 48; 5] 140301 1 3 (repeat (1, 2) 705778 ++ (322838, 2) :: (1, 1) :: repeat (1, 2) 4018579 ++ (14625211, 2) :: (1, 1) :: repeat (1, 2) 37230420 ++ (14459402, 2) :: (1, 1) :: repeat (1, 2) 297937662 ++ (87470969, 2) :: (1, 1) :: repeat (1, 2) 5775072811 ++ (21666072436, 2) :: (1, 1) :: repeat (1, 2) 365382682191 ++ (1780730899978, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [132251; 86512; 16539; 2817; 1428; 431; 266; 48; 5] 846079 1 1411559 ((322838, 2) :: (1, 1) :: repeat (1, 2) 4018579 ++ (14625211, 2) :: (1, 1) :: repeat (1, 2) 37230420 ++ (14459402, 2) :: (1, 1) :: repeat (1, 2) 297937662 ++ (87470969, 2) :: (1, 1) :: repeat (1, 2) 5775072811 ++ (21666072436, 2) :: (1, 1) :: repeat (1, 2) 365382682191 ++ (1780730899978, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  replace 846079 with (140301 + 705778)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 1411559 with (3 + 2 * 705778)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 2843: M pop12 (705778,) *)
  apply (pop12 705778 [132251; 86512; 16539; 2817; 1428; 431; 266; 48; 5] 140301 3 ((322838, 2) :: (1, 1) :: repeat (1, 2) 4018579 ++ (14625211, 2) :: (1, 1) :: repeat (1, 2) 37230420 ++ (14459402, 2) :: (1, 1) :: repeat (1, 2) 297937662 ++ (87470969, 2) :: (1, 1) :: repeat (1, 2) 5775072811 ++ (21666072436, 2) :: (1, 1) :: repeat (1, 2) 365382682191 ++ (1780730899978, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); closearith.
Qed.

(* CASCADE75cn: steps 2844-2850 of the CASCADE75 chain. *)
