Require Import Arith Lia.

(* NUM73X factored numeral identities (chunk 1). *)
Lemma NUM73X2 : 658375001408 = 658375001410 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
