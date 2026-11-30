Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 38). *)
Lemma NUM71X83 : 567886017 = 567886019 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
