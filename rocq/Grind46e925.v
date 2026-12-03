Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 848). *)
Lemma NUM78X1077 : 115201666 = 2 * 57600831 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
