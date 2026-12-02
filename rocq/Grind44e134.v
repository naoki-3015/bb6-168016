Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 219). *)
Lemma NUM76X409 : 232435983 = 232435985 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
