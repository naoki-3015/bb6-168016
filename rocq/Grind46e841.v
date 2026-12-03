Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 772). *)
Lemma NUM78X763 : 202961611 = 2 * 101480804 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
