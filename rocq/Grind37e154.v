Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 70). *)
Lemma NUM69X759 : 436776744 = S 436776743.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
