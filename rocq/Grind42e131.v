Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 216). *)
Lemma NUM74X317 : 83033128 = S 83033127.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
