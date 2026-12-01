Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 218). *)
Lemma NUM74X323 : 83033122 = 83033124 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
