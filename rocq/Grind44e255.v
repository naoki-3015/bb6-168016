Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 328). *)
Lemma NUM76X806 : 49603190 = S 49603189.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
