Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 452). *)
Lemma NUM78X2393 : 1159424848 = 2 * 40885536 + 1077653776.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
