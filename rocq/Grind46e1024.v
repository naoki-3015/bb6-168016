Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 937). *)
Lemma NUM78X1722 : 80498260 = 2 * 40249129 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
