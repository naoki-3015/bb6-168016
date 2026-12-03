Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1088). *)
Lemma NUM78X3356 : 40814555 = S 40814554.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
