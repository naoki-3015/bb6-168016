Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 437). *)
Lemma NUM78X717 : 1287173521 = 2 * 542105952 + 202961617.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
