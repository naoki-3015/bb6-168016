Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 320). *)
Lemma NUM76X24 : 51104431 = 51104430 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
