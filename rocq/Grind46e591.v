Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 547). *)
Lemma NUM78X1460 : 704913119 = 704913121 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
