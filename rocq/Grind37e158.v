Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 74). *)
Lemma NUM69X435 : 379530108 = 379530110 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
