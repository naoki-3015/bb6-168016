Require Import Arith Lia.

(* NUM66X factored numeral identities (chunk 35). *)
Lemma NUM66X246 : 102961226 = 102961227 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
