Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 391). *)
Lemma NUM75X172 : 126150656 = 2 * 18615206 + 88920244.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
