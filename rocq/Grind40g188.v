(* ================================================================= *)
(* Phase 72: CASCADE72 segments CASCADE72ku. *)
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
               Grind40g187.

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

Lemma CASCADE72ku : forall w,
  hsteps (HB [9050; 203; 20] 17438 1 31845 (repeat (1, 2) 73477 ++ (82551, 2) :: (1, 1) :: repeat (1, 2) 384064 ++ (154976, 2) :: (1, 1) :: repeat (1, 2) 2775046 ++ (260983, 2) :: (1, 1) :: repeat (1, 2) 15052702 ++ (15853402, 2) :: (1, 1) :: repeat (1, 2) 92204026 ++ (1055653983, 2) :: (1, 1) :: repeat (1, 2) 2590822304 ++ (200913046, 2) :: (1, 1) :: repeat (1, 2) 11147023757 ++ (41011264838, 2) :: (1, 1) :: repeat (1, 2) 104929788254 ++ (6976011099, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1)
         (HB [9050; 203; 20] 90915 1 178799 ((82551, 2) :: (1, 1) :: repeat (1, 2) 384064 ++ (154976, 2) :: (1, 1) :: repeat (1, 2) 2775046 ++ (260983, 2) :: (1, 1) :: repeat (1, 2) 15052702 ++ (15853402, 2) :: (1, 1) :: repeat (1, 2) 92204026 ++ (1055653983, 2) :: (1, 1) :: repeat (1, 2) 2590822304 ++ (200913046, 2) :: (1, 1) :: repeat (1, 2) 11147023757 ++ (41011264838, 2) :: (1, 1) :: repeat (1, 2) 104929788254 ++ (6976011099, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1).
Proof.
  intro w.
  replace 90915 with (17438 + 73477)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 178799 with (31845 + 2 * 73477)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 8844: M pop12 (73477,) *)
  apply (pop12 73477 [9050; 203; 20] 17438 31845 ((82551, 2) :: (1, 1) :: repeat (1, 2) 384064 ++ (154976, 2) :: (1, 1) :: repeat (1, 2) 2775046 ++ (260983, 2) :: (1, 1) :: repeat (1, 2) 15052702 ++ (15853402, 2) :: (1, 1) :: repeat (1, 2) 92204026 ++ (1055653983, 2) :: (1, 1) :: repeat (1, 2) 2590822304 ++ (200913046, 2) :: (1, 1) :: repeat (1, 2) 11147023757 ++ (41011264838, 2) :: (1, 1) :: repeat (1, 2) 104929788254 ++ (6976011099, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1); closearith.
Qed.

(* CASCADE72kv: steps 8845-8850 of the CASCADE72 chain. *)
