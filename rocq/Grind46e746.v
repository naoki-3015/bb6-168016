Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 687). *)
Lemma NUM78X3811 : 286139063 = 2 * 3355378 + 279428307.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
