Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 480). *)
Lemma NUM78X3165 : 928263183 = S 928263182.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
