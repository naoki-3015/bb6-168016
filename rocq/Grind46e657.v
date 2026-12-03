Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 606). *)
Lemma NUM78X1207 : 488802472 = 2 * 244401234 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
