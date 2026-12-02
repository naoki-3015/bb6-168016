Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 271). *)
Lemma NUM76X518 : 126740800 = 126740802 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
