Require Import Arith Lia.

(* NUM67X factored numeral identities (chunk 74). *)
Lemma NUM67X483 : 52511810 = 2 * 26255903 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
