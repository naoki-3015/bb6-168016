Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 39). *)
Lemma NUM71X88 : 567886015 = 567886017 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
