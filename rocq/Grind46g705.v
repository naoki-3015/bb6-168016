(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78apj. *)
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
               Grind46g704.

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

Lemma CASCADE78apj : forall w,
  hsteps (HB [70533; 26501; 16598; 2587; 1413; 321; 226; 48; 5] 125880 1 91543 (repeat (1, 2) 436024 ++ (1317129, 2) :: (1, 1) :: repeat (1, 2) 5397912 ++ (1847938, 2) :: (1, 1) :: repeat (1, 2) 30339022 ++ (178158953, 2) :: (1, 1) :: repeat (1, 2) 563772798 ++ (11786831869, 2) :: (1, 1) :: repeat (1, 2) 26316019268 ++ (40285902844, 2) :: (1, 1) :: repeat (1, 2) 200934202143 ++ (163962161359, 2) :: (1, 1) :: repeat (1, 2) 1034906998331 ++ (2267416180156, 2) :: (1, 1) :: repeat (1, 2) 7838800057222 ++ (2935927024185, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [70533; 26501; 16598; 2587; 1413; 321; 226; 48; 5] 561904 1 963591 ((1317129, 2) :: (1, 1) :: repeat (1, 2) 5397912 ++ (1847938, 2) :: (1, 1) :: repeat (1, 2) 30339022 ++ (178158953, 2) :: (1, 1) :: repeat (1, 2) 563772798 ++ (11786831869, 2) :: (1, 1) :: repeat (1, 2) 26316019268 ++ (40285902844, 2) :: (1, 1) :: repeat (1, 2) 200934202143 ++ (163962161359, 2) :: (1, 1) :: repeat (1, 2) 1034906998331 ++ (2267416180156, 2) :: (1, 1) :: repeat (1, 2) 7838800057222 ++ (2935927024185, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 561904 with (125880 + 436024)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 963591 with (91543 + 2 * 436024)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 29531: M pop12 (436024,) *)
  apply (pop12 436024 [70533; 26501; 16598; 2587; 1413; 321; 226; 48; 5] 125880 91543 ((1317129, 2) :: (1, 1) :: repeat (1, 2) 5397912 ++ (1847938, 2) :: (1, 1) :: repeat (1, 2) 30339022 ++ (178158953, 2) :: (1, 1) :: repeat (1, 2) 563772798 ++ (11786831869, 2) :: (1, 1) :: repeat (1, 2) 26316019268 ++ (40285902844, 2) :: (1, 1) :: repeat (1, 2) 200934202143 ++ (163962161359, 2) :: (1, 1) :: repeat (1, 2) 1034906998331 ++ (2267416180156, 2) :: (1, 1) :: repeat (1, 2) 7838800057222 ++ (2935927024185, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78apk: steps 29532-29537 of the CASCADE78 chain. *)
