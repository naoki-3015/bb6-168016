Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 116). *)
Lemma NUM69X441 : 100894932 = 100894933 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
