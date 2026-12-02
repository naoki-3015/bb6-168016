Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 129). *)
Lemma NUM76X13 : 1891086268 = S 1891086267.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
