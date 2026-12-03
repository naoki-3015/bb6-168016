Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 957). *)
Lemma NUM78X422 : 68350845 = S 68350844.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
