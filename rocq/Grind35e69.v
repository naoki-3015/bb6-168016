Require Import Arith Lia.

(* NUM67X factored numeral identities (chunk 71). *)
Lemma NUM67X8 : 63025377 = 2 * 11807025 + 39411327.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
