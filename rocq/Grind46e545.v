Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 505). *)
Lemma NUM78X2308 : 808834709 = 808834708 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
