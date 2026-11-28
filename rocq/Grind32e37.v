Require Import Arith Lia.

(* NUM64X factored numeral identities (chunk 42). *)
Lemma NUM64X63 : 63215890 = 63215892 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
