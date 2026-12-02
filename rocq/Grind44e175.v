Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 256). *)
Lemma NUM76X823 : 144130115 = 2 * 72065056 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
