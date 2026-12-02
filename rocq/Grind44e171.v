Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 252). *)
Lemma NUM76X824 : 144130120 = 2 * 72065056 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
