Require Import Arith Lia.
Require Import Grind43h.
Lemma P75s2866 : 7229697 + 1 <= 89086052.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
