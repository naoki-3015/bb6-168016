Require Import Arith Lia.

(* NUM65X factored numeral identities (chunk 7). *)
Lemma NUM65X19 : 1043013386 = S 1043013385.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
