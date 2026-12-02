Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 221). *)
Lemma NUM76X415 : 232435979 = 232435981 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
