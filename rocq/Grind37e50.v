Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 143). *)
Lemma NUM69X419 : 74020231 = 74020233 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
