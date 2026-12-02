Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 315). *)
Lemma NUM76X319 : 51407494 = S 51407493.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
