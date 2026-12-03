Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1018). *)
Lemma NUM78X4171 : 56802854 = 2 * 28401423 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
