Require Import Arith Lia.

(* NUM66X factored numeral identities (chunk 37). *)
Lemma NUM66X250 : 102961226 = S 102961225.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
