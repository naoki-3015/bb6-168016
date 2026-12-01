Require Import Arith Lia.
Require Import Grind43h.
Lemma P75u8492 : 1 <= 12353746699.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P75s4724 : 20952159 <= 24386362.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
