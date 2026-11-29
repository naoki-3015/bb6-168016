Require Import Arith Lia.

(* NUM66X factored numeral identities (chunk 28). *)
Lemma NUM66X257 : 203670313 = 203670312 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
