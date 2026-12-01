Require Import Arith Lia.
Require Import Grind43h.
Lemma P75s12480 : 2103290063 + 2 <= 7996951366.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P75u2297 : 1 <= 18615207.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
