Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 119). *)
Lemma NUM76X830 : 2198967369 = S 2198967368.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
